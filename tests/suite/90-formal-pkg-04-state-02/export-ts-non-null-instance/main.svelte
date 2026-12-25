<script lang="ts">
	export var x = $state({ n: 1 });
	function set() {
		x! = 2;
	}
</script>

<button onclick={set}>x</button>
