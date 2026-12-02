<script>
	export const k = 'const';
	export function f() {
		return 'fn';
	}
	let local = 'local';
	const c = 'c';
	export { c as renamed };
</script>

<p>{k} {f()} {c}</p>
