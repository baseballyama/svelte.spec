<svelte:options customRenderer="./renderer.js" />

<script module>
	const h = () => {};
</script>

<box id="e1" k="v8" onspin={h} onpingcapture={h}><box id="e2" k="v1" onzap={h} ontap={h}></box><box id="e3" k="v8" onzapcapture={h}></box></box><node id="e4" onzapcapture={h} onspin={h} ontap={h}></node><item id="e5" onping={h} ontap={h}><node id="e6" k="v2" onzap={h} onspin={h}></node></item>
