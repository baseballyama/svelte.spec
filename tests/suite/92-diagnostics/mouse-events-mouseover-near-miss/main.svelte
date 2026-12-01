<script>
	function f() {}
</script>

<button onmouseover={f} onfocus={f}>x</button>
<button onmouseover={f} onfocusin={f}>x</button>
<button onmouseover={f} {...rest}>x</button>
