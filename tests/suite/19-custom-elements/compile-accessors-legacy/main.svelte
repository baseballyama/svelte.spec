<script>
	export let a = 1;
	export let b = 'b';
	export function fn() {
		return 'fn';
	}
	$: console.log('a ' + a);
</script>

<p>{a} {b}</p>
