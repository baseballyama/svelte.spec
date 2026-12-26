<script lang="ts">
	let n: number = 1;
	function act(...xs: any[]): any {}
</script>

<p use:act={(() => { enum E { A } return 'x'; })()}>{n}</p>
