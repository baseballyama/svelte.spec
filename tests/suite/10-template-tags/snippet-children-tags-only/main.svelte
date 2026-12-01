<script>
	import Child from './Child.svelte';
</script>

<Child>{@const x = 1}</Child>
<Child>{const y = 2}</Child>
<Child>{#snippet foo()}{/snippet} <!-- c --></Child>
