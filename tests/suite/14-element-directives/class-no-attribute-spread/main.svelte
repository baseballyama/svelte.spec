<script>
	let props = $state({ class: 'a', id: 'x' });
</script>

<button onclick={() => (props = { class: 'b', id: 'y' })}>change</button>
<p {...{}} class:a={false}></p>
<p {...{ class: null }} class:a={false}></p>
<p {...{ class: 'a' }} class:a={false}></p>
<p {...props} class:a={false}></p>
