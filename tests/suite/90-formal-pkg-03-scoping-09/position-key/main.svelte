<script lang="ts">
	let n: number = 1;
	function act(...xs: any[]): any {}
</script>

{#key (() => { enum E { A } return 'x'; })()}{n}{/key}
