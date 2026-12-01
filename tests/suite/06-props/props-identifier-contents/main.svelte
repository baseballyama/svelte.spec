<script>
	import Child from './Child.svelte';

	let a = $state(1);
</script>

<button onclick={() => a++}>inc</button>
<Child {a} b="x" />
<Child a="y"><span>child content</span></Child>
