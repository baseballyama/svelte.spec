<script module>
	let a = 0;
	let b = 0;
	let c = 0;
	export function set(l) {
		for (a of l);
		for ([b] of l);
		for (const i of l) c = i;
	}
</script>

<script>
	let x;
	$: x = [a, b, c];
</script>

{x}
