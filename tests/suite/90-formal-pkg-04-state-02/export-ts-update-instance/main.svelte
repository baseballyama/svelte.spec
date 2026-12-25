<script lang="ts">
	export var x = $state({ n: 1 });
	function set() {
		x!++;
	}
</script>

<button onclick={set}>x</button>
