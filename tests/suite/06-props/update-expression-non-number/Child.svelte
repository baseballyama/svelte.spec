<script>
	let { big, text, other = '7', count = $bindable(5n) } = $props();

	/** @param {() => unknown} fn */
	function run(fn) {
		try {
			const value = fn();
			return `${typeof value} ${value}`;
		} catch (e) {
			return /** @type {Error} */ (e).name;
		}
	}

	const results = [
		run(() => big++),
		run(() => big),
		run(() => --big),
		run(() => text++),
		run(() => text),
		run(() => ++text),
		run(() => --other),
		run(() => count++),
		run(() => count)
	];
</script>

<p>{results.join(', ')}</p>
