<script>
	let color = "red";
	let top = "1px";
	let left = "1px";
	let width = 1;
	function f() {
		color = top = left = "";
		width = 2;
	}
	f();
</script>

<p style:color style:top={top} style:left|important style:width="{width}px"></p>
