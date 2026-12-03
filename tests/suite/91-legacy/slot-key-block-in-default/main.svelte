<script>
	import Component1 from './Component1.svelte';
	import Component2 from './Component2.svelte';
	let reset = false;
</script>

<Component1>
	{#key reset}
		<Component2 />
	{/key}
</Component1>
<button on:click={() => (reset = !reset)}>Reset!</button>
