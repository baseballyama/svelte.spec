<script>
	import Child from './Child.svelte';
	let text = 'a';
</script>

<Child><b slot="x">{text}</b></Child>
<button on:click={() => (text = 'b')}>b</button>
