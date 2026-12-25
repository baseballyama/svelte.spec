<script module>
	export var y = 1,
		x = $state({ n: 1 });
	export function set() {
		x.n = 2;
		x.n++;
		[x.n] = [3];
	}
</script>
