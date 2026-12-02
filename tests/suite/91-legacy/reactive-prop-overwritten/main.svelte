<script>
	import { onMount } from 'svelte';
	import Child from './Child.svelte';
	let child;
	onMount(() => {
		child.a = 2;
		console.log(child.doubled, document.querySelector('p').textContent);
		child.doubled = 3;
		console.log(child.doubled, document.querySelector('p').textContent);
	});
</script>

<Child bind:this={child} />
