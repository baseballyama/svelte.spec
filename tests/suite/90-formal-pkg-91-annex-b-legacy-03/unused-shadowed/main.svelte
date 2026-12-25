<script>
	export let a;
	export let b;
	function f(b) {
		return b;
	}
</script>

{#each [1] as a}{a}{f(a)}{/each}{{ a: 1 }.a}
