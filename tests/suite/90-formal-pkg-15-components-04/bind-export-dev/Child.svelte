<script>
	let { a } = $props();
	const show = (v) => (v === undefined ? '"undefined"' : typeof v === 'object' && v !== null ? '"[object]"' : JSON.stringify(v));
	console.log('init');
	export const value = 'exported';
	export function f() {}
</script>

<p>{show(a)}</p>
