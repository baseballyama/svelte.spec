<script lang="ts">
	let n: number = 1;
	function act(...xs: any[]): any {}
</script>

<button onclick={() => class { @act m() {} }}>{n}</button>
