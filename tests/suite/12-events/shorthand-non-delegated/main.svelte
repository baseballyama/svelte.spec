<script>
	function onping(e) {
		console.log('ping', e.eventPhase);
	}
	function onclickcapture(e) {
		console.log('click capture', e.eventPhase);
	}
</script>

<div {onclickcapture}>
	<p {onping}></p>
</div>
