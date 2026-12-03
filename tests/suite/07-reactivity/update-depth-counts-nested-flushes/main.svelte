<script>
	import { flushSync, untrack } from 'svelte';

	// phase 1: an effect that invalidates itself in every run, without nested flushes,
	// shows how many runs the implementation's round limit allows
	let a = $state(0);
	let measure = $state(false);
	let measured = 0;
	$effect(() => {
		if (!measure) return;
		measured++;
		a = a + 1;
	});

	// phase 2: the same, with a flushSync() in every run
	let s = $state(0);
	let t = $state(0);
	let go = $state(false);
	let runs = 0;
	let limit = 0;
	$effect(() => {
		if (!go) return;
		// every run adds at least one round to the counter of the flush, so a conforming implementation
		// throws after at most about `measured` runs; the guard ends the test if the implementation never stops
		if (++runs > limit) throw new Error('runaway');
		t = untrack(() => t) + 1;
		flushSync();
		s = s + 1;
	});

	export function phase1() {
		measure = true;
		try {
			flushSync();
		} catch {}
		measure = false;
		flushSync();
		return measured;
	}

	export function phase2() {
		limit = 2 * measured + 100;
		go = true;
		try {
			flushSync();
			return null;
		} catch (e) {
			return e;
		} finally {
			// end the effect, so that the batch of the failed flush completes
			go = false;
			s = -1;
			flushSync();
		}
	}
</script>
