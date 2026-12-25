<script module>
	export var x = $state({ n: 1 });
	export function set() {
		let x = 1;
		{
			x = 2;
		}
		[x] = [3];
	}
</script>
