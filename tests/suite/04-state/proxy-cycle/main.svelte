<script>
	const ping = $state({});
	ping.pong = { ping, text: 'hello' };
</script>

<button onclick={() => (ping.pong.text = 'bye')}>
	{ping.pong.ping.pong.ping.pong.text} {ping.pong.ping === ping}
</button>
