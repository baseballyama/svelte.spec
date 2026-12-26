<script lang="ts">
	let n: number = 1;
	function act(...xs: any[]): any {}
</script>

<input bind:value={() => n, () => (() => { enum E { A } return 'x'; })()} />
