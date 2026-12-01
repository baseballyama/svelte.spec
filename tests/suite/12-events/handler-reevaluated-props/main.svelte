<script>
	import Child from './Child.svelte';
	let h = $state(() => console.log('first'));
	let p = $state(undefined);
</script>

<Child onclick={h} onping={p} />
<button onclick={() => { h = () => console.log('second'); p = () => console.log('ping'); }}>change</button>
