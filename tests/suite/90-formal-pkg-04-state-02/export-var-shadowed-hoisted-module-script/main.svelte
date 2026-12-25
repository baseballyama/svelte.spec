<script module>
	export var x = $state({ n: 1 });
	export function set() {
		x = 1;
		if (x) {
			var x = 2;
		}
	}
</script>
