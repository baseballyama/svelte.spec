<script module>
	export var x = $state({ n: 1 });
	export function set() {
		[x = 1] = [2];
	}
</script>
