<script>
	import Child from './Child.svelte';
	let n = $state(1);
	const steps = [
		() => { n = 2; },
		() => { n = null; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child class={n} style="{n}px" data-x="a{n}" onclick={n} />
