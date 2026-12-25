<script module>
	export let x = $state({ n: 1 });
	export function set() {
		if (true) {
			x ??= 2;
		}
	}
</script>
