<svelte:options runes={false} namespace="html" immutable={false} accessors={false} preserveWhitespace={false} />

<script>
	export let p = 1;
	let o = { n: 1 };
	function change() {
		o.n += 1;
		o = o;
	}
</script>

<svelte:element this="a" on:click={change}>  {o.n} b  </svelte:element>
<p>{p}</p>

<style>
	p {
		color: red;
	}
</style>
