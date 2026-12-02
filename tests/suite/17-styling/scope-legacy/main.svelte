<script>
	import Child from './Child.svelte';
	export let cls = 'a';
	let active = false;
</script>

<button on:click={() => { active = !active; cls = 'b'; }}>toggle</button>
<p class={cls} class:active>own</p>
<Child />

<style>
	.a { color: red; }
	.b { color: blue; }
	.active { font-weight: bold; }
</style>
