<script module>
	export var { a: [x], ...r } = $state({ a: [1] });
	export function set() {
		x.n = 2;
		x.n++;
		[x.n] = [3];
	}
</script>
