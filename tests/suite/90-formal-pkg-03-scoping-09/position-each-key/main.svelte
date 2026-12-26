<script lang="ts">
	let n: number = 1;
	function act(...xs: any[]): any {}
</script>

{#each [n] as y ([y, class { accessor x = 1; }])}{n}{/each}
