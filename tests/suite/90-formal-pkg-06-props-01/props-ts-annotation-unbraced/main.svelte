<script lang="ts">
	interface T {
		a?: number;
	}
	if (Math.random() < 2) var p: T = $props();
</script>
