<script module lang="ts">
	export type Shape = 'circle' | 'square';
</script>

<script>
	let shape: Shape = 'circle';
</script>

<p>{shape as string}</p>
