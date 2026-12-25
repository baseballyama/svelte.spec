<script lang="ts">
	export var x = $state({ n: 1 });
	function set() {
		(x as any).n = 2;
	}
</script>

<button onclick={set}>x</button>
