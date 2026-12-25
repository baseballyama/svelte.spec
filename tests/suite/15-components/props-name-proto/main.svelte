<script>
	import Child from './Child.svelte';
</script>

<Child id="a" __proto__="b" />
<Child {...{ id: 'a' }} __proto__="b" />
