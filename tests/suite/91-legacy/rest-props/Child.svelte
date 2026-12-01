<script>
	export let a;
	let local;
	export { local as b };
	export const c = 3;
</script>

<input {...$$restProps} />
<p>{a} {local} {Object.keys($$restProps).join(',')}</p>
