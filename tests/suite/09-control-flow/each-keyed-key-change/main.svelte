<script>
	let messages = $state([{ id: 1, tmp: '', content: 'message 1' }]);
	function add() {
		const id = messages.length + 1;
		messages.push({ id: 0, tmp: String(id), content: 'message ' + id });
	}
	function commit() {
		const msg = messages.find((m) => m.id === 0);
		msg.tmp = '';
		msg.id = messages.indexOf(msg) + 1;
	}
</script>

<button onclick={add}>add</button>
<button onclick={commit}>commit</button>
<div>{#each messages as msg, i (msg.id + '_' + msg.tmp)}{#if i === 0}<p>first</p>{/if}<p>{msg.content}</p>{/each}</div>
