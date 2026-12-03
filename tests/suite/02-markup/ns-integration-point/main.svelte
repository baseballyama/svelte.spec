<script>
	let n = $state(0);
</script>

<svg><desc><x-a>{n}</x-a></desc><title><i>{n}</i></title></svg>
<math><mi><b>{n}</b></mi><mtext><span>{n}</span></mtext></math>
<button onclick={() => n++}>b</button>
