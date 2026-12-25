<script>
	let id = $props.id();
	export const f = () => (id.x = 1);
	export const g = (id) => (id = 'x');
	export const h = [id, `${id}-x`];
</script>

<p {id}>{id}</p>
