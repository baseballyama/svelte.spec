<script>
	export let a, b = 1;
	export var c;
	export let { d, e: [f] } = { d: 1, e: [2] };
	let g;
	let h;
	export { g, h as i };
</script>

{b}{f}
