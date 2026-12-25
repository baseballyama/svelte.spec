<script>
	import { getContext } from 'svelte';

	// the promises that evaluations wait for: P(n) settles with n
	const waiting = [];
	// the runs of the effects
	const effects = [];

	function P(n) {
		return new Promise((resolve) => waiting.push({ n, resolve }));
	}

	async function f0() {
		let r = 0;
		$effect(() => void effects.push(1));
		r += await P(1);
		try {
			$effect(() => void effects.push(1));
		} catch {
		}
		try {
			getContext('key');
		} catch {
		}
		return r;
	}

	globalThis.__formal_pkg_08_async_04_script_concurrent = {
		effects,
		resolve(n) {
			const found = waiting.filter((w) => w.n === n);
			for (const w of found) {
				waiting.splice(waiting.indexOf(w), 1);
				w.resolve(n);
			}
			return found.length;
		}
	};

	const k0 = f0();
	$effect(() => void effects.push(1));
	await P(2);
	$effect(() => void effects.push(1));
	await k0;
</script>

<p>done</p>
