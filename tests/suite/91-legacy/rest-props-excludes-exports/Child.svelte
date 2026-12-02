<script>
	export let a;
	export const k = 1;
	export function f() {}
	let local;
	export { local as renamed };
</script>

<p>{a} {Object.keys($$restProps).sort().join(',')}</p>
