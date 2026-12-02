<script>
	import Child from './Child.svelte';
	let h = () => console.log('first');
	let p = undefined;
</script>

<Child onclick={h} onping={p} />
<button class="change" onclick={() => { h = () => console.log('second'); p = () => console.log('ping'); }}>change</button>
