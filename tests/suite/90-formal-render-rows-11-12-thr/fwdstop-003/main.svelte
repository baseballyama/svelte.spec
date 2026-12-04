<script>
	import Child from './Child.svelte';

	const calls = (globalThis.__calls = []);
	const stops = {"a":false,"b":false,"c":false};
	const fn = (name) => (e) => {
		calls.push(name);
		if (stops[name]) e.stopPropagation();
	};
	const f = { a: fn('a'), b: fn('b'), c: fn('c'), none: undefined };
	let cur = $state("none");
	globalThis.__set = (x) => (cur = x);
</script>

<div onclick={() => calls.push('outer')}>
	<Child onclick={f[cur]}>
		<span onclick={(e) => {
			calls.push('inner');
			e.stopPropagation();
		}} data-target></span>
	</Child>
</div>
