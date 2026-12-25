<script lang="ts">
	interface T {
		a?: number;
	}
	function f() {
		let p: T = $props();
	}
</script>
