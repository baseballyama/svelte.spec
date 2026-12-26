<script lang="ts">
	let n: number = 1;
	function act(...xs: any[]): any {}
</script>

<p {@attach () => void class { constructor(private x: number) {} }}>{n}</p>
