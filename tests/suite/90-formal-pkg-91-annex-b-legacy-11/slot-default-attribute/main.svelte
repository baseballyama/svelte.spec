<script>
	import Child from './Child.svelte';
	let a = 'a';
</script>

<Child>
	<p slot="default">{a}</p>
	<b slot="x">x</b>
</Child><button onclick={() => { a = 'b' }}>x</button>
