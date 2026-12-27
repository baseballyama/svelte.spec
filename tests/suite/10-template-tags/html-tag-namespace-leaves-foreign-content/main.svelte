<script>
	let markup = $state('<g></g><div><rect></rect></div><circle></circle>');
</script>

<button onclick={() => (markup = '<g><div></div><circle></circle></g>')}>change</button>
<svg>{@html markup}</svg>
<svg><path></path>{@html markup}</svg>
<math><mrow>{@html '<mi>a</mi><div></div><mo>b</mo>'}</mrow></math>
