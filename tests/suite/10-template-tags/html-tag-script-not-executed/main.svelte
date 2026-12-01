<script>
	let markup = $state('');
</script>

<button onclick={() => (markup = '<span>s</span><script>window.__html_tag_ran = true</' + 'script>')}>insert</button>
<div>{@html markup}</div>
