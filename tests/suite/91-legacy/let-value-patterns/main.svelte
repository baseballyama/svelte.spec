<script>
	import Child from './Child.svelte';
</script>

<Child let:x={[a = 1, ...rest]} let:y={{ b, c: d, ...others }}>{a}{rest}{b}{d}{others}</Child>
