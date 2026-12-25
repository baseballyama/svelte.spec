<script>
	import Child from './Child.svelte';
	let { a, b } = {};
	let xs = [];
	function f() {
		return {};
	}
	const g = f;
	const h = f;
</script>

<p out:f={[async (y = 1) => { for await (const z of a) await z; }]}></p>
