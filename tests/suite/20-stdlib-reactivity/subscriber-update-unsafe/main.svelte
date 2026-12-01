<script>
	import { createSubscriber } from 'svelte/reactivity';
	import { untrack } from 'svelte';

	/** @type {(() => void) | undefined} */
	let update;
	let starts = 0;
	const subscribe = createSubscriber((u) => {
		update = u;
		starts++;
	});

	function read() {
		subscribe();
		return 'subscribed';
	}

	let n = $state(0);

	/** @param {() => void} fn */
	function attempt(fn) {
		if (n === 0 || !update) return 'init';
		try {
			fn();
			return 'ok';
		} catch (e) {
			return /state_unsafe_mutation/.test(/** @type {Error} */ (e).message) ? 'unsafe' : String(e);
		}
	}

	const direct = $derived.by(() => attempt(() => update?.()));
	const untracked = $derived.by(() => attempt(() => untrack(() => update?.())));
</script>

<p>{read()}</p>
<output>{direct} {untracked}</output>
<button onclick={() => n++}>go</button>
