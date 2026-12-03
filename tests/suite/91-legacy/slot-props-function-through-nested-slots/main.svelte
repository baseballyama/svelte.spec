<script>
	import Outer from './Outer.svelte';
	let a = 'a';
	let b = 'b';
</script>

<Outer let:outerCall {a} {b}>
	<button on:click={outerCall}>click me</button>
</Outer>
<button class="set" on:click={() => { a = '1'; b = '2'; }}>set</button>
