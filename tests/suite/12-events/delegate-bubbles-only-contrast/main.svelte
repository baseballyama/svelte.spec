<div oninput={() => console.log('div input')}>
	<input oninput={() => console.log('input delegated')} onping={() => console.log('input ping')} />
</div>
