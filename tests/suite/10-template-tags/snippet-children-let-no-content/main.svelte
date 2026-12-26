<script>
	import C from './C.svelte';

	const text = 'attribute';
</script>

<C let:x />
<C let:x></C>
<C let:x>
	<!-- comment -->
</C>
<C let:x children={text}>{x}</C>
<C let:x>{x}</C>
