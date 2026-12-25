<script>
	import Child from './Child.svelte';
	const b = 'instance';
</script>

<Child let:b t={b}><i>{b}</i>{#if true}<i>{b}</i>{/if}</Child>
<i>{b}</i>
