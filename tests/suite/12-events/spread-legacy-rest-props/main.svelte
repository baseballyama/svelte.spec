<script>
	import Child from './Child.svelte';
	let handler = () => console.log('first');
	const attrs = { onping: () => console.log('ping'), onclickcapture: () => console.log('capture') };
</script>

<Child onclick={handler}>x</Child>
<p {...attrs}></p>
<button class="swap" onclick={() => (handler = () => console.log('second'))}>swap</button>
