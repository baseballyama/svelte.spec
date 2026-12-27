const requests = new Map();

function request(key) {
	console.log(key);
	return new Promise((fulfil) => requests.set(key, fulfil));
}

export const load_script = () => request('script');
export const load_other = () => request('other');
export const settle = (key, value) => requests.get(key)(value);
