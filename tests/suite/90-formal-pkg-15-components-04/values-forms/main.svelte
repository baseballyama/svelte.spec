<script>
	import Child from './Child.svelte';
	const o = {"x":1};
</script>

<Child a b="text" c=unquoted d="a &amp; b &lt;" e="" f={0} g={null} h={undefined} i={false} j={o} k="true" />
